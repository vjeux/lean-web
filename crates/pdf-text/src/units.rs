//! The units of a PDF (spec 004 FR25): each of its clauses that says something of what the text is about, each algorithm, figure and
//! table with a number, by which everybody cites them, and each correction that its publisher lists.

use std::collections::BTreeSet;

use rfc_text::notation::{Construct, Named, construct_of_each, constructs, form};
use rfc_text::pages::{Paragraph, paragraphs};
use rfc_text::units::{EXAMPLES, PROSE, is_about_a_text, is_of_data, kind, says_nothing_of_its_subject};
use units::citations::{Labels, references as called};
use units::rules::{Bound, bound};
use units::sentences::{Form, Passage};
use units::{Kind, Role, Said, Tree, Unit};

use crate::corrections::Correction;
use crate::document::{Block, Document, Section};
use crate::lines::PICTURE;

/// A PDF, or a part of a text that has several.
#[derive(Clone, Debug)]
pub struct Text {
    /// The name of its input.
    pub name: String,
    /// The one that comments cite it by: `sp800-38a-add`.
    pub cited: String,
    /// What stands in front of the names of its units: `Part 2, ` in SM2's standard, which has five.
    pub part: String,
}

/// What a document is read with to count its units.
struct Reader<'a> {
    of: &'a Text,
    document: &'a Document,
    named: Named,
    /// What its passages begin as, by what the text says of words in capitals.
    empty: Passage,
    /// The algorithms with a number.
    all: BTreeSet<String>,
    tree: &'a Tree,
}

/// Whether some blocks have a sentence that binds whoever builds what the text describes. In front of a text stand others too: who may
/// publish it, patents, where comments go. Those are known by their place: a page with one of these headings or with the copyright of the
/// text, and what follows the ITU's foreword.
fn binds<'a>(blocks: impl Iterator<Item = &'a Block>, document: &Document) -> bool {
    const OF_THE_LAW: [&str; 3] = ["authority", "document conventions", "patent disclosure notice"];
    let mut passage = Passage::default();
    let blocks: Vec<&Block> = blocks.collect();
    let title = |block: &Block| rfc_text::units::title(&block.text());
    let end = blocks.iter().position(|block| title(block) == "foreword").unwrap_or(blocks.len());
    let is_of_law =
        |block: &&&Block| block.text().starts_with('©') || OF_THE_LAW.contains(&title(block).as_str());
    let page = |block: &Block| block.lines.first().map(|placed| placed.page);
    let pages_of_law: BTreeSet<Option<usize>> =
        blocks.iter().filter(is_of_law).map(|block| page(block)).collect();
    for block in blocks[..end].iter().filter(|block| !pages_of_law.contains(&page(block))) {
        passage.push(&document.joined(&block.text()), Form::Prose);
    }
    !passage.sentences().is_empty()
}

/// Every unit of a document.
pub fn units(of: &Text, document: &Document, corrections: &[Correction], tree: &Tree) -> Vec<Said> {
    let blocks = || document.sections.iter().flat_map(|section| &section.blocks);
    let whole: String = blocks().map(Block::text).collect();
    let numbered: Vec<String> = blocks().filter_map(numbered_part).collect();
    // The numbers of the algorithms go on through all of a text. Where they begin again in a section, they say nothing outside of it.
    let is_once = |name: &String| numbered.iter().filter(|other| *other == name).count() == 1;
    let all = if numbered.iter().all(is_once) { numbered.into_iter().collect() } else { BTreeSet::new() };
    let empty = if whole.contains("RFC 2119") { Passage::default() } else { Passage::without_convention() };
    let reader = Reader { of, document, named: Named::of(&whole), empty, all, tree };
    let mut found: Vec<Said> = Vec::new();
    // What stands before the first heading is a unit where it binds: the covers of most texts do not.
    let announced = announcement(document);
    if announced.is_empty() && binds(document.front.iter(), document) {
        found.extend(reader.unit("front", &Section::default(), &document.front));
    }
    let of_front = |(name, blocks): &(String, Vec<Block>)| reader.unit(name, &Section::default(), blocks);
    found.extend(announced.iter().filter_map(of_front));
    for section in &document.sections {
        let is_announced = |block: &&Block| announced.iter().any(|(_, blocks)| blocks.contains(block));
        let blocks: Vec<&Block> = section.blocks.iter().filter(|block| !is_announced(block)).collect();
        if is_apart(section, &blocks, document) {
            continue;
        }
        // An algorithm is a unit of its own, and what stands around it is that of the section.
        let mut own: Vec<Block> = Vec::new();
        let mut parts: Vec<(String, Vec<Block>)> = Vec::new();
        for block in blocks {
            if let Some(name) = numbered_part(block).filter(|name| reader.all.contains(name)) {
                parts.push((name, vec![block.clone()]));
                continue;
            }
            match parts.last_mut().filter(|(_, blocks)| goes_on(blocks, block)) {
                Some((_, blocks)) => blocks.push(block.clone()),
                None => own.push(block.clone()),
            }
        }
        found.extend(reader.unit(&section.name, section, &own));
        found.extend(parts.iter().filter_map(|(name, blocks)| reader.unit(name, section, blocks)));
    }
    for (i, correction) in corrections.iter().enumerate() {
        let name = format!("correction {}", i + 1);
        let by = tree.told(&of.cited, &name).and_then(|told| told.by.get(&Role::Library));
        let by = by.cloned().unwrap_or_default();
        let unit = Unit {
            text: of.name.clone(),
            unit: name.clone(),
            kind: Kind::Requirement,
            waits: if by.is_empty() { vec!["a correction".to_string()] } else { vec![] },
            uses: correction.sections.clone(),
            excluded: None,
        };
        found.push(Said { unit, section: name, by, ..Said::default() });
    }
    // X.520 has two clauses with the number 9.1.7.
    let names: Vec<String> = found.iter().map(|own| own.unit.unit.clone()).collect();
    for (i, Said { unit, .. }) in found.iter_mut().enumerate() {
        let before = names[..i].iter().filter(|name| **name == unit.unit).count();
        if before > 0 {
            unit.unit = format!("{} ({})", unit.unit, before + 1);
        }
    }
    found
}

/// The announcement in front of a FIPS, by its items: `announcement 7` is what an implementation may do.
fn announcement(document: &Document) -> Vec<(String, Vec<Block>)> {
    let before = document.sections.iter().take_while(|section| section.number.is_none());
    let blocks = document.front.iter().chain(before.flat_map(|section| &section.blocks));
    let mut found: Vec<(String, Vec<Block>)> = Vec::new();
    for block in blocks {
        let text = block.text();
        let next = found.len() + 1;
        let is_next =
            text.starts_with(&format!("{next}. ")) && (next > 1 || text.contains("Name of Standard"));
        // The table of contents comes behind it.
        if text.contains("....") || text.contains(". . . .") {
            break;
        }
        match found.last_mut() {
            _ if is_next => found.push((format!("announcement {next}"), vec![block.clone()])),
            Some((_, blocks)) => blocks.push(block.clone()),
            None => {}
        }
    }
    found
}

/// The clauses that say nothing of what the text is about, where no sentence binds: covers, lists of references, thanks. Tables of contents
/// have the titles of others, whatever they say.
fn is_apart(section: &Section, blocks: &[&Block], document: &Document) -> bool {
    const CONTENTS: [&str; 5] =
        ["contents", "list of algorithms", "list of figures", "list of tables", "table of contents"];
    const LISTS: [&str; 4] =
        ["bibliography", "normative references", "references", "reports on information security technology"];
    const IN_FRONT: [&str; 6] = ["abstract", "authority", "foreword", "history", "keywords", "summary"];
    let is_one_of =
        |list: &[&str], section: &Section| list.contains(&rfc_text::units::title(&section.title).as_str());
    let is_list =
        |section: &Section| is_one_of(&LISTS, section) || says_nothing_of_its_subject(&section.title);
    let is_cover = section.number.is_none() && section.page < 3;
    // A clause with a number that is about keywords is about those of a language, and is no list for a library.
    let is_of_a_language = is_one_of(&["keywords"], section) && section.number.is_some();
    let is_in_front = is_one_of(&IN_FRONT, section) && !is_of_a_language;
    let is_aside = with_parents(section, document).any(is_list) || is_in_front || is_cover;
    // The ITU's normative references say only how they are to be read, by their place: a paragraph in front of the list and notes.
    let is_foreword = |block: &Block| rfc_text::units::title(&block.text()) == "foreword";
    let is_itu = document.front.iter().any(is_foreword)
        || document.sections.iter().any(|other| rfc_text::units::title(&other.title) == "foreword");
    let is_of_references = |parent: &Section| {
        let is_references = rfc_text::units::title(&parent.title) == "normative references";
        let is_in_two = parent.number.as_ref().is_some_and(|number| number.to_string().starts_with('2'));
        is_references && is_in_two && is_itu
    };
    // Who publishes a text, by which law, and where comments go: NIST's authority and the foreword on the back of a cover, both without a
    // number. A clause of that name counts, as in SP 800-38A, and so does a foreword further on, as in SP 800-67.
    let is_of_law = section.number.is_none() && is_one_of(&["authority"], section)
        || is_cover && is_one_of(&["foreword"], section);
    with_parents(section, document).any(|section| is_one_of(&CONTENTS, section))
        || is_of_law
        || with_parents(section, document).any(is_of_references)
        || is_aside && !binds(blocks.iter().copied(), document)
}

/// The section and those it is in.
fn with_parents<'a>(section: &'a Section, document: &'a Document) -> impl Iterator<Item = &'a Section> {
    let parents = document.sections.iter().filter(move |other| {
        section.number.as_ref().zip(other.number.as_ref()).is_some_and(|(own, other)| own.is_below(other))
    });
    std::iter::once(section).chain(parents)
}

/// `Algorithm 9`, for the block that begins an algorithm with its name.
fn numbered_part(block: &Block) -> Option<String> {
    let number = crate::document::part(&block.lines.first()?.line.text())?.to_string();
    Some(format!("Algorithm {number}"))
}

/// Whether an algorithm goes on with a block: up to its last step, or to the next paragraph of prose at the margin.
fn goes_on(blocks: &[Block], next: &Block) -> bool {
    const PARTS: [&str; 9] = [
        "Input",
        "Output",
        "Prerequisite",
        "Steps",
        "Computes",
        "Generates",
        "Verifies",
        "Context",
        "Return",
    ];
    let text = next.text();
    let is_part = PARTS.iter().any(|part| text.starts_with(part));
    let is_step = crate::document::is_item(&text);
    let has_step = blocks.iter().any(|block| crate::document::is_item(&block.text()));
    let first = blocks.first().map_or(0.0, Block::left);
    let is_right = next.left() > first + 6.0;
    // The first line below the name says in italics what it does.
    let is_first = blocks.len() == 1 && next.lines.first().is_some_and(|placed| placed.line.is_italic);
    is_part || is_step || is_first || is_right || !has_step && next.lines.len() < 4
}

/// The blocks as paragraphs with their indentation, as an RFC has them, each with how far to the right it begins. The ITU puts a bar between
/// the names that a text has there and at the ISO, `Rec. ITU-T X.680 | ISO/IEC 8824-1`, which is not one between the columns of a table.
fn as_paragraphs(blocks: &[Block]) -> Vec<(Paragraph, f64)> {
    let without_bars = |text: String| match text.contains("| ISO")
        || text.contains("Recommendation |")
        || text.ends_with(" |")
    {
        true => text.replace(" |", " /"),
        false => text,
    };
    let margin = blocks.iter().map(Block::left).fold(f64::MAX, f64::min);
    let of = |block: &Block| {
        let lines: Vec<String> = block
            .lines
            .iter()
            .map(|placed| {
                let indentation = ((placed.line.left() - margin) / 6.0).round().max(0.0) as usize;
                format!("{}{}", " ".repeat(indentation), without_bars(placed.line.text()))
            })
            .collect();
        // One that stands further down in the block begins where its own first line does.
        let mut at = 0;
        let own = paragraphs(&lines).into_iter().map(|paragraph| {
            let left = block.lines.get(at).map_or(0.0, |placed| placed.line.left());
            at += paragraph.lines.len();
            (paragraph, left)
        });
        own.collect::<Vec<_>>()
    };
    blocks.iter().flat_map(of).filter(|(paragraph, _)| !paragraph.lines.is_empty()).collect()
}

impl Reader<'_> {
    /// The unit of some blocks of a section; none where there are none.
    fn unit(&self, name: &str, section: &Section, blocks: &[Block]) -> Option<Said> {
        let Reader { of, document, named, tree, .. } = *self;
        let paragraphs = as_paragraphs(blocks);
        if paragraphs.is_empty() {
            return None;
        }
        let mut passage = self.empty.clone();
        let mut prose = String::new();
        let is_algorithm = name.starts_with("Algorithm ");
        let (paragraphs, places): (Vec<Paragraph>, Vec<f64>) = paragraphs.into_iter().unzip();
        let own = paragraphs.iter().zip(places).zip(construct_of_each(&paragraphs, named));
        for ((paragraph, left), construct) in own {
            let text = document.joined(&paragraph.text());
            passage.push_at(&text, form(paragraph, named), left);
            let is_picture = text.contains(PICTURE).then_some(Construct::Figure);
            let construct = if is_algorithm { Some(Construct::Steps) } else { construct.or(is_picture) };
            if let Some(construct) = construct {
                passage.is_of(kind(&[construct].into(), &Passage::default(), false), construct.waits());
            }
            prose += &text;
            prose.push('\n');
        }
        let mut constructs = constructs(&paragraphs, named);
        if is_algorithm {
            constructs.insert(Construct::Steps);
        }
        if prose.contains(PICTURE) {
            constructs.insert(Construct::Figure);
        }
        let is_data = with_parents(section, document).any(|section| is_of_data(&section.title));
        let is_informative = with_parents(section, document).any(|section| is_about_a_text(&section.title));
        let says_nothing =
            passage.sentences().is_empty() && constructs.iter().all(|one| *one == Construct::Figure);
        let is_prose = says_nothing && (is_informative || section.number.is_none());
        let Bound { mut waits, by } =
            bound(&passage, tree, (&of.name, &of.cited), name, is_data, !constructs.is_empty());
        if by.is_empty() {
            waits.extend(constructs.iter().map(|construct| construct.waits()));
            if is_prose {
                waits = [PROSE].into();
            } else if is_data {
                waits.insert(EXAMPLES);
            } else if waits.is_empty() {
                waits.insert("a definition in words");
            }
        }
        let uses = self.uses(name, &prose);
        let of_parts = passage.parts().into_iter().map(|(_, says)| self.uses(name, says)).collect();
        let unit = Unit {
            text: of.name.clone(),
            kind: if is_prose { Kind::Prose } else { kind(&constructs, &passage, is_data) },
            waits: waits.into_iter().map(str::to_string).collect(),
            uses: uses.into_iter().collect(),
            excluded: tree.left_out(&of.cited, name).map(str::to_string),
            unit: format!("{}{name}", of.part),
        };
        let title = section.title.clone();
        Some(Said { unit, section: name.to_string(), passage, title, by, uses: of_parts, ..Said::default() })
    }

    /// What a unit names: other sections and algorithms, and other texts. `[?]` stands in front of a section that is not there.
    fn uses(&self, name: &str, prose: &str) -> BTreeSet<String> {
        let Reader { of, document, all, .. } = self;
        let named = called(&with_signs(prose, document), &of.cited, &Labels::new());
        let own = |place: units::citations::Citation| match place.section {
            Some(other) if place.text == of.cited && document.section(&other).is_none() => {
                Some(format!("[?]:{other}"))
            }
            Some(other) if place.text == of.cited => (other != name).then_some(other),
            None if place.text == of.cited => None,
            None => Some(place.text),
            Some(other) => Some(format!("{}:{other}", place.text)),
        };
        let mut uses: BTreeSet<String> = named.into_iter().filter_map(own).collect();
        uses.extend(algorithms(prose).into_iter().filter(|other| other != name && all.contains(other)));
        uses
    }
}

/// The algorithms with a number that a text names.
fn algorithms(prose: &str) -> BTreeSet<String> {
    let line = prose.split_whitespace().collect::<Vec<_>>().join(" ");
    let numbers = line.match_indices("Algorithm ").filter_map(|(at, word)| {
        let rest = &line[at + word.len()..];
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        (digits > 0).then(|| format!("Algorithm {}", &rest[..digits]))
    });
    numbers.collect()
}

/// The text with `section` in front of every number of a section. The ITU has only the numbers, `(see 8.1.5)`, and names other texts by
/// two numbers, `Rec. ITU-T X.681 | ISO/IEC 8824-2, 14.6`. NIST writes `Sec. 6.5`.
fn with_signs(prose: &str, document: &Document) -> String {
    const SIGNS: [&str; 12] = [
        "section",
        "sections",
        "clause",
        "clauses",
        "appendix",
        "appendices",
        "annex",
        "annexes",
        "§",
        "§§",
        "table",
        "figure",
    ];
    let words: Vec<&str> = prose.split_whitespace().collect();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    while i < words.len() {
        let word = words[i];
        // ` | ISO/IEC 8824-2,`: the same text by another number.
        if matches!(word, "|" | "/")
            && words.get(i + 1) == Some(&"ISO/IEC")
            && words.get(i + 2).is_some_and(|n| n.contains('-'))
        {
            let end = words[i + 2].trim_start_matches(|c: char| c.is_ascii_digit() || c == '-');
            if let Some(last) = out.last_mut() {
                last.push_str(end);
            }
            i += 3;
            continue;
        }
        let inside = word.trim_matches(|c: char| !c.is_ascii_alphanumeric());
        // `8.3-8.11`
        let (inside, last) =
            inside.split_once(['-', '–']).map_or((inside, None), |(first, last)| (first, Some(last)));
        let before = out.last().map(|word| word.trim_matches(|c: char| !c.is_alphabetic()).to_lowercase());
        let is_dotted = inside.contains('.') && document.section(inside).is_some();
        // `X.681, 14.6`, but not the year in `X.681, 2021`, nor a number of another ITU text, `X.680, X.681`.
        let is_of_the_itu = |word: &String| {
            let number = word.strip_prefix("X.").and_then(|rest| rest.strip_suffix(','));
            number.is_some_and(|number| number.len() == 3 && number.bytes().all(|b| b.is_ascii_digit()))
        };
        let is_number = inside.contains('.') || inside.len() < 3;
        let is_of_other = out.last().is_some_and(is_of_the_itu)
            && is_number
            && rfc_text::sections::Number::parse(inside).is_some()
            && inside.starts_with(|c: char| c.is_ascii_digit());
        match word {
            "Sec." | "Sect." => out.push("Section".into()),
            _ if (is_dotted || is_of_other) && !before.is_some_and(|word| SIGNS.contains(&word.as_str())) => {
                let whole = last.unwrap_or(inside);
                let end = &word[word.rfind(whole).unwrap_or(0) + whole.len()..];
                let to = last.map(|last| format!(" to {last}")).unwrap_or_default();
                out.push(format!("section {inside}{to}{end}"));
            }
            _ => out.push(word.to_string()),
        }
        i += 1;
    }
    out.join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::document::Placed;
    use crate::lines::{Cell, Line};

    /// A line of a page, in bold where it begins with `*`.
    fn line(text: &str, page: usize) -> Placed {
        let own = text.trim_start().trim_start_matches('*');
        let left = 72.0 + 6.0 * (text.len() - text.trim_start().len()) as f64;
        let cell = Cell { text: own.to_string(), left, right: left + 100.0, is_bold: text.contains('*') };
        let line = Line {
            cells: vec![cell],
            base: 100.0,
            size: 10.0,
            is_bold: text.contains('*'),
            is_italic: false,
            is_fixed: false,
            is_turned: false,
            bold: 0,
            italic: 0,
            plain: 0,
            is_artifact: false,
        };
        Placed { line, page }
    }

    /// A section with its paragraphs, whose lines have ` / ` between them.
    fn section(name: &str, title: &str, page: usize, paragraphs: &[&str]) -> Section {
        let block = |text: &&str| Block { lines: text.split(" / ").map(|text| line(text, page)).collect() };
        let number = rfc_text::sections::Number::parse(name);
        let blocks = paragraphs.iter().map(block).collect();
        Section { name: name.to_string(), number, title: title.to_string(), page, heading: vec![], blocks }
    }

    fn shown(document: &Document, corrections: &[Correction], tree: &Tree) -> Vec<String> {
        let of = Text { name: "fips9".into(), cited: "fips9".into(), part: String::new() };
        let show = |unit: Unit| {
            format!("{} {:?}: {}; {}", unit.unit, unit.kind, unit.waits.join(" & "), unit.uses.join(" "))
        };
        units(&of, document, corrections, tree).into_iter().map(|own| show(own.unit)).collect()
    }

    fn standard() -> Document {
        let front = [
            "1. Name of Standard. Keys (FIPS 9).",
            "2. Implementations. A mathematically equivalent set of steps / may replace them.",
            "3. Qualifications. Users shall guard their keys.",
        ];
        let algorithm = [
            "A step is as Sec. 2.1 says, and as in Algorithm 2.",
            "*Algorithm 1 Make(d)",
            "  1: d ← 2",
            "  2: return d",
            "The result shall be kept.",
            "*Algorithm 2 Use(d)",
            "  1: return Make(d)",
        ];
        let sections = vec![
            section("Abstract", "Abstract", 1, &front),
            section("Table of Contents", "Table of Contents", 2, &["1 Keys that shall be made . . . . 3"]),
            section("1", "Introduction", 3, &["This standard is about keys."]),
            section(
                "2",
                "Keys",
                3,
                &["A key is a number (see 9.9 of Rec. ITU-T X.690 | ISO/IEC 8825-1, 8.1)."],
            ),
            section("2.1", "How they are made", 3, &algorithm),
            section("A", "Examples", 4, &["The key is 9d61b19deffd5a60."]),
            section("B", "References", 5, &["[1] A text. It shall be read as amended."]),
            section("C", "References", 5, &["[1] Another text."]),
        ];
        Document { sections, ..Document::default() }
    }

    /// spec 004 FR25: the units of a small standard: the items of its announcement, its clauses, its algorithms apart from what stands
    /// around them, and its corrections. A list of references is one only where a sentence of it binds.
    #[test]
    fn units_of_a_document() {
        let correction = Correction { sections: vec!["2.1".into()], ..Correction::default() };
        let expected = [
            "announcement 1 Prose: somebody to look at it; ",
            "announcement 2 Prose: somebody to look at it; ",
            "announcement 3 Requirement: a sentence that says what must be; ",
            "1 Prose: somebody to look at it; ",
            "2 Definition: a definition in words; x690:8.1",
            "2.1 Requirement: a sentence that says what must be; Algorithm 2",
            "Algorithm 1 Algorithm: steps; ",
            "Algorithm 2 Algorithm: steps; ",
            "A Data: examples and test vectors; ",
            "B Requirement: a sentence that says what must be; ",
            "correction 1 Requirement: a correction; 2.1",
        ];
        assert_eq!(shown(&standard(), &[correction], &Tree::default()), expected);
    }

    /// spec 004 FR25: the keywords of a language are a clause of its text. In front of a text, without a number, they are what it can be found by.
    #[test]
    fn keywords_of_a_language_count() {
        for (number, found) in [("3.8", 1), ("", 0)] {
            let document = Document {
                sections: vec![section(number, "Keywords", 9, &["if else while"])],
                ..Document::default()
            };
            assert_eq!(shown(&document, &[], &Tree::default()).len(), found, "{number}");
        }
    }

    /// spec 004 FR25: what is cited and quoted in a library is done, by the names that a text gives its parts.
    #[test]
    fn units_are_done_by_their_names() {
        let mut tree = Tree::default();
        let source = "/-- FIPS 9, Algorithms 1 and 2, and correction 1 -/ /-- \"The result shall be kept\" (FIPS 9, 2.1) -/
            /-- FIPS 9, announcement 3: \"Users shall guard their keys\" -/";
        tree.add("subprojects/crypto/lean/Crypto/Keys.lean", source);
        let correction = Correction { sections: vec!["2.1".into()], ..Correction::default() };
        let units = shown(&standard(), &[correction], &tree);
        let done: Vec<&str> = units
            .iter()
            .filter(|unit| unit.contains(": ; "))
            .map(|unit| &unit[..unit.find(':').unwrap()])
            .collect();
        let expected = [
            "announcement 3 Requirement",
            "2.1 Requirement",
            "Algorithm 1 Algorithm",
            "Algorithm 2 Algorithm",
            "correction 1 Requirement",
        ];
        assert_eq!(done, expected);
    }

    /// spec 004 FR25: algorithms whose numbers begin again in another section are steps of these, and a front without items is a unit
    /// where it binds, but for what stands on a page of the law in front of a text.
    #[test]
    fn numbers_that_begin_again() {
        let algorithm = ["*Algorithm 1 Make(d)", "  1. Let d be 2.", "  2. Return d."];
        let front = |text: &str| section("", "", 1, &[text]).blocks;
        let mut document = Document {
            sections: vec![section("1", "Keys", 1, &algorithm), section("2", "Points", 1, &algorithm)],
            front: section("", "", 1, &["Authority", "Offices shall use this text."]).blocks,
            ..Document::default()
        };
        let expected = ["1 Algorithm: steps; ", "2 Algorithm: steps; "];
        assert_eq!(shown(&document, &[], &Tree::default()), expected);
        // A foreword on the back of a cover, and one that stands further on.
        for (page, found) in [(2, 2), (4, 3)] {
            let mut document = document.clone();
            document.sections.insert(0, section("Foreword", "Foreword", page, &["Comments should be sent."]));
            assert_eq!(shown(&document, &[], &Tree::default()).len(), found);
        }
        document.front = front("This text must not be used.");
        let first = shown(&document, &[], &Tree::default()).remove(0);
        assert_eq!(first, "front Requirement: a sentence that says what must be; ");
    }

    /// spec 004 FR25: the numbers of sections as the ITU and NIST write them, `(see 8.1.5)`, `Sec. 6.5`, and of other texts of the ITU,
    /// which have two names.
    #[test]
    fn sections_without_a_word() {
        let numbers = ["8.1.5", "6.5"].map(|number| section(number, "", 1, &["x"]));
        let document = Document { sections: numbers.into(), ..Document::default() };
        for (text, expected) in [
            ("The octets (see 8.1.5) are", "The octets (see section 8.1.5) are"),
            ("in Sec. 6.5 and 9.9", "in Section 6.5 and 9.9"),
            ("Table 8.1.5 and clause 6.5", "Table 8.1.5 and clause 6.5"),
            ("Rec. ITU-T X.681 | ISO/IEC 8824-2, 14.6 has", "Rec. ITU-T X.681, section 14.6 has"),
            ("Rec. ITU-T X.681 / ISO/IEC 8824-2, 14.6 has", "Rec. ITU-T X.681, section 14.6 has"),
            ("Rec. ITU-T X.509 | ISO/IEC 9594-8, 7.2)", "Rec. ITU-T X.509, section 7.2)"),
            ("Rec. ITU-T X.509, 2019, and X.680, X.681", "Rec. ITU-T X.509, 2019, and X.680, X.681"),
            ("X.683 | ISO/IEC 8824-4, 8.3-8.11, with", "X.683, section 8.3 to 8.11, with"),
        ] {
            assert_eq!(with_signs(text, &document), expected, "{text}");
        }
    }
}
