//! What a page says, part by part (spec 004 FR25): each sentence of its prose, each figure, each piece of code, and each table that is no unit by itself, with the sentences in its cells. A part has its number in
//! its section, `gvar#processing/3`, or in its table, `gvar/'gvar' header/2`, and by that comments and marks say which one they are about. Only headings and captions have none.

use std::collections::BTreeSet;

use units::marked::is_only_a_number;
use units::sentences::{Binding, Form, Passage};

use crate::rows::{structures, values, with_bytes};
use crate::{Block, Page, Section, Table};

/// What a part is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Said {
    Sentence,
    /// A sentence of an item of a list with numbers.
    Step,
    /// What stands for a picture, and the words behind it.
    Figure,
    Code,
    /// A table that is no unit by itself, all of its cells.
    Table,
}

/// A part of a section or of a table.
#[derive(Clone, Debug)]
pub struct Part {
    pub said: Said,
    pub words: String,
    /// What the words in it bind to that say what has to be.
    pub bindings: BTreeSet<Binding>,
    /// Which block of its section it is in, or which cell of its table, one row after the other.
    pub at: usize,
    /// Where its links lead, each with its words.
    pub links: Vec<(String, String)>,
}

/// The tables of a page that are units by themselves, by their numbers: structures, numbers with a meaning, and examples with their bytes.
pub fn tables_of_their_own(page: &Page) -> BTreeSet<usize> {
    let structures = structures(page).0.into_iter().flat_map(|table| table.tables);
    structures
        .chain(values(page).0.into_iter().flat_map(|table| table.tables))
        .chain(with_bytes(page))
        .collect()
}

/// The sentences of a paragraph, each with the links that it has.
fn sentences(words: &str, links: &[(String, String)], said: Said, at: usize) -> Vec<Part> {
    let mut passage = Passage::default();
    passage.push(words, Form::Prose);
    let bound = passage.places_that_bind(&[]);
    let own = passage.places_of_parts().into_iter().map(|(_, place)| {
        let words = passage.text()[place.clone()].to_string();
        let bindings = bound.iter().filter(|(of, ..)| *of == place).map(|(_, binding, _)| *binding).collect();
        let links = links.iter().filter(|(_, own)| words.contains(own.as_str())).cloned().collect();
        Part { said, words, bindings, at, links }
    });
    own.filter(|part| !is_only_a_number(&part.words)).collect()
}

/// The parts of a section in their order: the first one has the number 1.
pub fn parts(page: &Page, section: &Section, of_their_own: &BTreeSet<usize>) -> Vec<Part> {
    let mut found = Vec::new();
    for (at, block) in section.blocks.iter().enumerate() {
        let whole = |said: Said, words: String, links: Vec<(String, String)>| Part {
            said,
            words,
            bindings: BTreeSet::new(),
            at,
            links,
        };
        match block {
            Block::Text(own) => found.extend(sentences(&own.text(), &own.words.links(), Said::Sentence, at)),
            Block::Step(own) => found.extend(sentences(&own.text(), &own.words.links(), Said::Step, at)),
            Block::Figure(own) => found.push(whole(Said::Figure, own.text(), own.words.links())),
            Block::Code { lines, .. } => found.push(whole(Said::Code, lines.join("\n"), vec![])),
            Block::Table(table) if !of_their_own.contains(table) => {
                let table = &page.tables[*table];
                let rows = std::iter::once(&table.columns).chain(&table.rows);
                let words = rows.map(|row| row.join(" | ")).collect::<Vec<_>>().join("\n");
                found.push(whole(Said::Table, words, table.links()));
                found.extend(of_cells(table).into_iter().map(|part| Part { at, ..part }));
            }
            Block::Table(_) | Block::Heading(_) | Block::Caption(_) | Block::Empty(_) => {}
        }
    }
    found.retain(|part| !part.words.trim().is_empty());
    found
}

/// How many words a cell has that says something without a full stop: `Any character not currently assigned or otherwise reserved in Unicode`, and not `Number of records`.
const LONG: usize = 8;

/// The sentences in the cells of a table: what ends as one, what says what has to be, and what is as long as one. What stands for a picture is none.
pub fn of_cells(table: &Table) -> Vec<Part> {
    let (mut found, links) = (Vec::new(), table.links());
    for (at, cell) in table.said().into_iter().flatten().enumerate() {
        let is_one = |part: &Part| {
            let count = part.words.split_whitespace().count();
            let ends = part.words.trim_end_matches([')', '"', '”', '\'']).ends_with(['.', '!', '?']);
            !part.bindings.is_empty() || ends && count > 2 || count >= LONG
        };
        found.extend(sentences(&cell, &links, Said::Sentence, at).into_iter().filter(is_one));
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25, spec 064 FR23: everything that a section says has its number, also what stands behind a picture or in a cell; a table that is a unit by itself has numbers of its own.
    #[test]
    fn everything_has_its_number() {
        let page = crate::page(
            "a",
            "# A\n\n## B\n\nIt is one (see 4. or e.g. 5). It must be red.\n\n1. Take it.\n\n![A box](x.png) Example: a box. It is open.\n\n```\na = b\n```\n\n\
             | Class | Members |\n|---|---|\n| ![A lid. It is red.](y.png) | Every lid that is red |\n| C | All that are neither a lid nor a box here |\n| D | It should be new. Or not. |\n\n*Header*\n\n\
             | Type | Name | Description |\n|---|---|---|\n| uint16 | version | Set to 1. This must be so. Optional. |\n\nThe end.\n",
        );
        let own = tables_of_their_own(&page);
        let show = |part: &Part| {
            format!("{:?} {} {}", part.said, part.bindings.len(), part.words.replace('\n', " / "))
        };
        let all: Vec<String> = parts(&page, &page.sections[1], &own).iter().map(show).collect();
        assert_eq!(
            all,
            [
                "Sentence 0 It is one (see 4. or e.g. 5).",
                "Sentence 1 It must be red.",
                "Step 0 Take it.",
                "Figure 0 A box Example: a box. It is open.",
                "Code 0 a = b",
                "Table 0 Class | Members / A lid. It is red. | Every lid that is red / C | All that are neither a lid nor a box here / D | It should be new. Or not.",
                "Sentence 0 All that are neither a lid nor a box here",
                "Sentence 1 It should be new.",
                "Sentence 0 The end.",
            ]
        );
        let all: Vec<String> = of_cells(&page.tables[1]).iter().map(show).collect();
        assert_eq!(all, ["Sentence 0 Set to 1.", "Sentence 1 This must be so."]);
    }
}
