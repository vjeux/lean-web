//! The units of both texts, by what they are (spec 072 FR3): each paragraph with its sentences, the rules of the grammar, the declarations and the rows of its tables. What both texts say
//! themselves that it only explains, by being a note, an example, a footnote or a reference forward, is counted beside them and is no unit.

use std::collections::BTreeMap;

use units::sentences::{Form, Passage};
use units::{Counted, Kind, Said, Unit};

use crate::show;
use crate::text::{Beside, Block, Clause, Piece, Text, What, by_label, plain};

/// A paragraph with what belongs to it.
pub struct Paragraph<'a> {
    pub clause: &'a Clause,
    /// `p3`, and `p3a` for one that the draft has not.
    pub name: String,
    pub blocks: Vec<&'a Block>,
}

/// The paragraphs of a text in their order, each once.
pub fn paragraphs(text: &Text) -> Vec<Paragraph<'_>> {
    let mut found: Vec<Paragraph> = Vec::new();
    for clause in &text.clauses {
        let first = found.len();
        for block in &clause.blocks {
            let name = Block { item: vec![], beside: None, ..block.clone() }.place();
            match found[first..].iter_mut().find(|own| own.name == name) {
                Some(own) => own.blocks.push(block),
                None => found.push(Paragraph { clause, name, blocks: vec![block] }),
            }
        }
    }
    found
}

/// The declarations of a piece of code, each up to its `;` or to the end of its body: a template head belongs to what follows it.
pub fn declarations(code: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut own = String::new();
    let mut depth = 0_i32;
    for line in code.lines() {
        let without = line.split("//").next().unwrap_or_default();
        if without.trim_start().starts_with('#') && depth == 0 {
            found.push(line.trim().to_string());
            continue;
        }
        for c in without.chars() {
            own.push(c);
            depth += match c {
                '{' | '(' | '[' => 1,
                '}' | ')' | ']' => -1,
                _ => 0,
            };
            if depth == 0 && (c == ';' || c == '}') {
                let is_empty = own.trim().trim_end_matches(';').is_empty();
                match found.last_mut().filter(|_| is_empty) {
                    Some(last) => last.push_str(own.trim()),
                    None => found.push(own.trim().to_string()),
                }
                own.clear();
            }
        }
        own.push('\n');
    }
    if !own.trim().is_empty() {
        found.push(own.trim().to_string());
    }
    found.iter().map(|own| own.split_whitespace().collect::<Vec<_>>().join(" ")).collect()
}

/// What of a paragraph is a unit, part by part.
pub fn passage(paragraph: &Paragraph) -> Passage {
    let mut passage = Passage::default();
    let text = |line: &[Piece]| {
        plain(line, &|piece| if let Piece::Footnote(_) = piece { String::new() } else { by_label(piece) })
    };
    for block in paragraph.blocks.iter().filter(|block| block.beside.is_none()) {
        let left = 20.0 * block.item.len() as f64;
        let mut part = |words: &str, kind: Kind, waits: &'static str| {
            passage.push_at(words, Form::Notation, left);
            passage.is_of(kind, waits);
        };
        match &block.what {
            What::Words(line) => {
                // The number of an item is no sentence of its own.
                let front = if block.front.trim().is_empty() { "" } else { "— " };
                passage.push_at(&format!("{front}{}", text(line)), Form::Prose, left);
            }
            What::Grammar(rules) => {
                for rule in rules {
                    part(&show::rule(rule), Kind::Production, "a production");
                }
            }
            What::Declaration(code) => {
                for own in declarations(&text(code)) {
                    part(&own, Kind::Structure, "a declaration");
                }
            }
            What::Table(table) => {
                let row =
                    |row: &Vec<Vec<Piece>>| row.iter().map(|cell| text(cell)).collect::<Vec<_>>().join(" | ");
                for own in &table.rows {
                    part(&row(own), Kind::Table, "a row of a table");
                }
            }
            What::Code(code) | What::Forms(code) => part(&text(code), Kind::Structure, "code"),
            What::Formula(line) => part(&text(line), Kind::Definition, "a formula"),
            What::Figure(label) => part(label, Kind::Definition, "a figure"),
        }
    }
    passage
}

/// The units of a text, for the counter of all texts.
pub fn counted(text: &Text, input: &str, file: &str) -> Counted {
    let unit = |paragraph: &Paragraph| {
        let name = format!("{}.{}", paragraph.clause.label, paragraph.name);
        let passage = passage(paragraph);
        let count = passage.parts().len();
        let unit = Unit { text: input.into(), unit: name.clone(), kind: Kind::Definition, ..Unit::default() };
        Said { unit, section: name, passage, uses: vec![Default::default(); count], ..Said::default() }
    };
    let units = paragraphs(text).iter().map(unit).filter(|said| !said.passage.is_empty()).collect();
    Counted { text: input.into(), cited: input.into(), file: file.into(), units }
}

/// The names of the productions in the clauses that begin so and ask for something: `lean::rules` reads each of them, and refuses one that it can't read.
pub fn productions(text: &Text, front: &str) -> Vec<String> {
    let mut found = Vec::new();
    for paragraph in paragraphs(text)
        .iter()
        .filter(|own| !own.clause.is_informative && own.clause.label.starts_with(front))
    {
        let passage = passage(paragraph);
        for (number, (at, _)) in passage.places_of_parts().into_iter().enumerate() {
            if passage.construct(at).is_some_and(|(_, waits)| waits == "a production") {
                found.push(format!("{}.{}/{}", paragraph.clause.label, paragraph.name, number + 1));
            }
        }
    }
    found
}

/// How many there are of each form, in the text that asks for something and, under `beside`, in what only explains.
pub fn forms(text: &Text, is_of: impl Fn(&Clause) -> bool) -> BTreeMap<&'static str, usize> {
    let mut found: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut add = |form: &'static str, count: usize| *found.entry(form).or_default() += count;
    for clause in text.clauses.iter().filter(|clause| is_of(clause)) {
        add("clauses", 1);
        let mut beside: Option<Beside> = None;
        for block in &clause.blocks {
            if block.beside.is_some() && block.beside != beside {
                let form = match block.beside {
                    Some(Beside::Note(_)) => "beside: notes",
                    Some(Beside::Example(_)) => "beside: examples",
                    Some(Beside::Footnote(_)) => "beside: footnotes",
                    _ => "beside: references forward",
                };
                add(form, 1);
            }
            beside = block.beside;
        }
    }
    for paragraph in paragraphs(text).iter().filter(|own| is_of(own.clause)) {
        let passage = passage(paragraph);
        if passage.is_empty() {
            continue;
        }
        add("paragraphs", 1);
        add("sentences that bind", passage.sentences().len());
        for (at, _) in passage.places_of_parts() {
            add(passage.construct(at).map_or("sentences", |(_, waits)| waits), 1);
        }
        for block in paragraph.blocks.iter().filter(|block| block.beside.is_none()) {
            match &block.what {
                What::Grammar(rules) => {
                    add("ways of a production", rules.iter().map(|rule| rule.ways.len()).sum())
                }
                What::Table(_) => add("tables", 1),
                _ => {}
            }
        }
    }
    found
}
